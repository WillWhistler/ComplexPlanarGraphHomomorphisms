module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitL
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegAdjoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The adjoint law of the left leg of a chart at the cell (Lemma 15.17)

Lemma 15.17 (the reader bends).

At the cell, the left leg `cellLegL χ` of a chart `χ : H → W Wᵛ` read at the copied point pair has the adjoint law
`L_bᴴ = Σ_b' c(b, b') L_b'` as soon as the chart read at the copied point pair is conjugated by exchanging the two
coordinates of `W Wᵛ` and recombining the coordinates of `H` by `c` (`cellMidL_legL_adjoint`): the premise `hLd` of
`coordPointAct_dagger_of_support`.
-/

@[expose] public section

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

/-- **The adjoint law of the left leg of a chart at the cell** (Lemma 15.17): when
`conj χ((x, x') | b) = Σ_b' c(b, b') χ((x', x) | b')` for the chart read at the copied point pair,
`L_bᴴ = Σ_b' c(b, b') L_b'`. -/
theorem cellMidL_legL_adjoint {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (c : Fine.wordTy (YB) ((CBaseY) H) → Fine.wordTy (YB) ((CBaseY) H) → ℂ)
    (hχd : ∀ (x x' : Fin q × Unit) (b : Fine.wordTy (YB) ((CBaseY) H)),
      star (pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x x') (cellPairPt S, b)) =
        ∑ b', c b b' * pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' x) (cellPairPt S, b'))
    (b : Fine.wordTy (YB) ((CBaseY) H)) :
    (cellMidL Y (cellLegL Y χ) b)ᴴ = ∑ b', c b b' • cellMidL Y (cellLegL Y χ) b' := by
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
  have e := (cellPtRead Y).cutLAct_legL_adjoint (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hχ
    (cellCapWvW_actual Y) ((EActY).rightUnitor_mem _)
    (cellPosL_actual Y) (Equiv.refl (Fin q × Unit)) (cellPairPt S)
    (fun t t' x x' => (hP t t' x x').trans (if_congr Iff.rfl rfl rfl)) () (fun _ => rfl)
    (fun s s' o v => (hevr s s' o v).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (her u w).trans (if_congr Iff.rfl rfl rfl)) c hχd b
  have hl : cellLegL Y χ = (χ ▷ cellW Y) ≫ PtRead.legTail (cellCapWvW Y) (cellPosL Y) := rfl
  rw [hl]
  ext x' x
  have e2 := congrFun (congrFun e ((cellWEquiv Y).symm x')) ((cellWEquiv Y).symm x)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    smul_eq_mul] at e2 ⊢
  exact e2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
