module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitL
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The unit law of the right leg of a chart at the cell (Lemmas 15.17 and 15.16)

Lemma 15.17 and Lemma 15.16 (the chart carries the unit to the cut
coevaluation).

A map `e` on a word `X` conjugate by the right unitor to `X ◁ p`, for a closed map `p` read as the indicator of the
point `t₀`, reads as the cut `Q` of the points reached past `X` at `t₀` (`PtRead.rd_eq_passCut_of_rightUnitor`); so the
position of the cell on `Wᵛ` reads as the cut of the copied point pair (`pairReadAll_cellPosR`). At the cell, the right
leg `cellLegR χ` of a chart `χ : H → W Wᵛ` then has the unit law `Σ_a η(a) R_(t, a) = c Q_t³`, and `c Q_t` when the
cut is idempotent (`sum_smul_cellMidR_legR`, `sum_smul_cellMidR_legR_of_idem`), as soon as the chart carries `η` at the
copied point pair to `c` times the coordinate pairing and to zero at the other points: the premise `hR` of
`hunit_of_legs`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

set_option linter.unusedSimpArgs false in
/-- **A map conjugate by the right unitor to a closed point indicator reads as the cut past the word**: if
`ρ ≫ e = (X ◁ p) ≫ ρ` and `p` reads as the indicator of `t₀`, then `e_(t t')(y | y') = Σ_z conj pass((z, t₀), (t, y))
pass((z, t₀), (t', y'))`. -/
theorem rd_eq_passCut_of_rightUnitor {X : C} (hX : K.wire X) {e : X ⟶ X} {p : 𝟙_ C ⟶ 𝟙_ C} (he : K.act e)
    (hp : K.act p) (hρ : K.act (ρ_ X).hom) (hconj : (ρ_ X).hom ≫ e = (X ◁ p) ≫ (ρ_ X).hom)
    (hρr : ∀ u w, K.rd (ρ_ X).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens X (𝟙_ C) w.2).1 then 1 else 0)
    (t₀ : K.Pt) (hpr : ∀ s s' o o', K.rd p (s, o) (s', o') = if s = t₀ ∧ s' = t₀ then 1 else 0)
    (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀) (t t' : K.Pt) (y y' : K.ι X) :
    K.rd e (t, y) (t', y') = ∑ z, star (K.pass X (z, t₀) (t, y)) * K.pass X (z, t₀) (t', y') := by
  have h1 : ∀ f : K.ι (𝟙_ C) → ℂ, ∑ o, f o = f o₀ := fun f =>
    Finset.sum_eq_single o₀ (fun b _ hb => absurd (ho b) hb) (by simp)
  have h := congrFun (congrFun (congrArg K.rd hconj) (t, y)) (t', K.pt X (𝟙_ C) y' o₀)
  rw [K.rd_comp hρ he, K.rd_comp (K.act_whiskerLeft hX hp) hρ, Matrix.mul_apply, Matrix.mul_apply,
    K.sum_pair, K.sum_pair] at h
  simp only [hρr, K.tens_pt, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and, ptSum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, K.sum_tens X (𝟙_ C), h1] at h
  rw [h, K.rd_whiskerLeft hX hp]
  simp only [K.tens_pt, hpr, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and, ptSum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The left unitor reads as the second coordinate when its inverse does**, the identity reading as `1`. -/
theorem rd_leftUnitor_hom_of_inv {X : C} (hli : K.act (λ_ X).inv) (hl : K.act (λ_ X).hom)
    (hid : ∀ u w, K.rd (𝟙 X) u w = if u = w then 1 else 0)
    (hinv : ∀ u w, K.rd (λ_ X).inv u w = if u.1 = w.1 ∧ (K.tens (𝟙_ C) X u.2).2 = w.2 then 1 else 0)
    (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀) (u : K.Pt × K.ι X) (w : K.Pt × K.ι (𝟙_ C ⊗ X)) :
    K.rd (λ_ X).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) X w.2).2 then 1 else 0 := by
  have e := congrArg K.rd (Iso.inv_hom_id (λ_ X))
  rw [K.rd_comp hli hl] at e
  have e1 := congrFun (congrFun e u) (w.1, (K.tens (𝟙_ C) X w.2).2)
  rw [Matrix.mul_apply, K.sum_pair, hid] at e1
  simp only [K.sum_tens (𝟙_ C) X, hinv, K.tens_pt, mul_ite, mul_one, mul_zero, ite_and, ptSum_ite_irrel,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1
  have h1 : ∀ f : K.ι (𝟙_ C) → ℂ, ∑ o, f o = f o₀ := fun f =>
    Finset.sum_eq_single o₀ (fun b _ hb => absurd (ho b) hb) (by simp)
  rw [h1] at e1
  have hw : w = (w.1, K.pt (𝟙_ C) X o₀ (K.tens (𝟙_ C) X w.2).2) := by
    refine Prod.ext rfl ?_
    show w.2 = (K.tens (𝟙_ C) X).symm (o₀, (K.tens (𝟙_ C) X w.2).2)
    rw [← ho (K.tens (𝟙_ C) X w.2).1]
    exact ((K.tens (𝟙_ C) X).symm_apply_apply w.2).symm
  rw [hw, K.tens_pt, e1]
  exact if_congr Prod.ext_iff rfl rfl

/-- **The cut past a word with a magic passage is the block of the passage**: `Q_t = P_(t₀ t)`, the blocks being
self-adjoint idempotents. -/
theorem passCut_eq_passageBlock {X : C} (hch : CheckerboardBlockProjections (K.pass X)) (t₀ t : K.Pt) :
    K.passCut X t₀ t = passageBlock (K.pass X) t₀ t := by
  have hh := (hch.hermitian t₀ t).eq
  have hp := (hch.idempotent t₀ t).eq
  calc K.passCut X t₀ t = (passageBlock (K.pass X) t₀ t)ᴴ * passageBlock (K.pass X) t₀ t := by
        ext y' y
        simp only [passCut, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    _ = passageBlock (K.pass X) t₀ t := by rw [hh, hp]

end PtRead

end SymPlGH.Evaluation.Odd.Chains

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

/-- **The position of the cell on `Wᵛ` reads as the cut past `Wᵛ` at the copied point pair.** -/
theorem pairReadAll_cellPosR (t t' : oneSlotPt S) (y y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y (cellPosR Y) (t, y) (t', y') =
      ∑ z, star (cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (t, y)) *
        cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (t', y') := by
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have e0 : cellPosR Y = (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom := rfl
  have hconj : (ρ_ (cellWv Y)).hom ≫ cellPosR Y = (cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom :=
    (congrArg (fun g => (ρ_ (cellWv Y)).hom ≫ g) e0).trans
      (Iso.hom_inv_id_assoc (ρ_ (cellWv Y)) ((cellWv Y ◁ cellPosAW Y) ≫ (ρ_ (cellWv Y)).hom))
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ (cellWv Y)).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (cellWv Y) (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y hWv) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  have a := (cellPtRead Y).rd_eq_passCut_of_rightUnitor (show (cellPtRead Y).wire (cellWv Y) from rfl)
    (cellPosR_actual Y) (cellPosAW_actual Y) ((EActY).rightUnitor_mem _) hconj
    (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl)) (cellPairPt S)
    (fun s s' o o' => (pairReadAll_cellPosAW Y s s' o o').trans (if_congr Iff.rfl rfl rfl)) () (fun _ => rfl)
    t t' y y'
  exact a

/-- **The unit law of the right leg of a chart at the cell** (Lemmas 15.17 and 15.16): when the chart read at the copied
point pair carries `η` to `c` times the coordinate pairing, and to zero at the other points,
`Σ_a η(a) R_(t, a) = c Q_t³` with `Q_t` the cut past `Wᵛ` at the copied point pair. -/
theorem sum_smul_cellMidR_legR {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (η : Fine.wordTy (YB) ((CBaseY) H) → ℂ) (c : ℂ)
    (hχu : ∀ (x' z : Fin q × Unit),
      ∑ b, η b * pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, b) =
        if z = x' then c else 0)
    (hχ0 : ∀ s, s ≠ cellPairPt S → ∀ w, ∑ b, η b * pairReadAll Y χ (s, w) (s, b) = 0) (t : oneSlotPt S) :
    ∑ a, η a • cellMidR Y (cellLegR Y χ) (t, a) =
      c • ((cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t * ((cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t *
        (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t)).submatrix (cellWireLetterEquiv Y true).symm
          (cellWireLetterEquiv Y true).symm := by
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
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hlr := (cellPtRead Y).rd_leftUnitor_hom_of_inv (X := cellWv Y)
    (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).leftUnitor_mem _)
    (fun u w => (congrFun (congrFun (pairReadAll_id_wire Y hWv) u) w).trans Matrix.one_apply)
    (fun u w => (congrFun (congrFun (pairReadAll_leftUnitor_inv Y hWv) u) w).trans
      ((Matrix.one_apply).trans (if_congr Prod.ext_iff rfl rfl))) () (fun _ => rfl)
  have her : ∀ (t : oneSlotPt S) (y y' : Fine.wordTy (YB) ((CBaseY) (cellWv Y))),
      (cellPtRead Y).rd (cellPosR Y) (t, y) (t, y') = (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t y y' :=
    fun t y y' => pairReadAll_cellPosR Y t t y y'
  have e := (cellPtRead Y).sum_smul_cutRAct_legR (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hχ
    (cellCapWvW_actual Y) ((EActY).leftUnitor_mem _) (cellPosR_actual Y) (Equiv.refl (Fin q × Unit))
    (cellPairPt S) () (fun _ => rfl)
    (fun s s' o v => (hevr s s' o v).trans (if_congr Iff.rfl rfl rfl)) hlr her η c
    (fun x' z => (hχu x' z).trans (if_congr Iff.rfl rfl rfl)) hχ0 t
  have hl : cellLegR Y χ = (cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫
      (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom ≫ cellPosR Y := rfl
  rw [hl]
  ext y' y
  have e2 := congrFun (congrFun e ((cellWireLetterEquiv Y true).symm y')) ((cellWireLetterEquiv Y true).symm y)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul] at e2 ⊢
  exact e2

/-- **The unit law of the right leg at the cell with an idempotent cut**: `Σ_a η(a) R_(t, a) = c Q_t`. -/
theorem sum_smul_cellMidR_legR_of_idem {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (η : Fine.wordTy (YB) ((CBaseY) H) → ℂ) (c : ℂ)
    (hχu : ∀ (x' z : Fin q × Unit),
      ∑ b, η b * pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, b) =
        if z = x' then c else 0)
    (hχ0 : ∀ s, s ≠ cellPairPt S → ∀ w, ∑ b, η b * pairReadAll Y χ (s, w) (s, b) = 0) (t : oneSlotPt S)
    (hQ : (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t * (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t =
      (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t) :
    ∑ a, η a • cellMidR Y (cellLegR Y χ) (t, a) =
      c • ((cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t).submatrix (cellWireLetterEquiv Y true).symm
        (cellWireLetterEquiv Y true).symm := by
  have a := sum_smul_cellMidR_legR Y hχ η c hχu hχ0 t
  rw [hQ, hQ] at a
  exact a

/-- **The unit law of the right leg of a chart at the cell** (Lemma 15.17, the premise `hR` of `hunit_of_legs`): the
cut past `Wᵛ` is the block `P_(t₀ t)` of the magic passage of `Wᵛ`, so `Σ_a η(a) R_(t, a) = c P_(t₀ t)`. -/
theorem sum_smul_cellMidR_legR_block {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (η : Fine.wordTy (YB) ((CBaseY) H) → ℂ) (c : ℂ)
    (hχu : ∀ (x' z : Fin q × Unit),
      ∑ b, η b * pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, b) =
        if z = x' then c else 0)
    (hχ0 : ∀ s, s ≠ cellPairPt S → ∀ w, ∑ b, η b * pairReadAll Y χ (s, w) (s, b) = 0) (t : oneSlotPt S) :
    ∑ a, η a • cellMidR Y (cellLegR Y χ) (t, a) =
      c • (passageBlock ((cellPtRead Y).pass (cellWv Y)) (cellPairPt S) t).submatrix (cellWireLetterEquiv Y true).symm
        (cellWireLetterEquiv Y true).symm := by
  have hch : CheckerboardBlockProjections ((cellPtRead Y).pass (cellWv Y)) := by
    change CheckerboardBlockProjections (cellPairPassMat Y (cellWv Y))
    rw [cellPairPassMat_eq_pairPassage]
    exact pairPassage_magic _
  have hQ := (cellPtRead Y).passCut_eq_passageBlock hch (cellPairPt S) t
  have hQ2 : (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t * (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t =
      (cellPtRead Y).passCut (cellWv Y) (cellPairPt S) t := by
    rw [hQ]
    exact (hch.idempotent (cellPairPt S) t).eq
  have a := sum_smul_cellMidR_legR_of_idem Y hχ η c hχu hχ0 t hQ2
  rw [hQ] at a
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
